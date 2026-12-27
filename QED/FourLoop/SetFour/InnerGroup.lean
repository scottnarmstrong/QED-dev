/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerValue
public import QED.FourLoop.SetFour.GraphGroupD
public import QED.FourLoop.SetFour.InnerRegulators
public import QED.ChainProof.RegDecouple
public import QED.FourLoop.SetFour.InnerLaw
public import QED.FourLoop.SetFour.InnerProjValue
public import QED.FourLoop.SetFour.InnerLimit
public import QED.FourLoop.SetFour.InnerOuter

/-!
# Group IV(d): the coefficient

The 18 diagrams with a light-by-light loop inside the open line and the external photon on that
line. The amplitude at fixed regulators exists near rest, and its Pauli form factor is as close to
`setIVdValue` as one likes at small momentum transfer. Removing the regulators gives
`a1EightSetIVd`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Filter Topology
open QED.WickModel (Params)
open QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Ring

namespace QED.FourLoop.InnerLight

/-- The value of group IV(d) at fixed regulators. -/
noncomputable def setIVdValue (m μ Λ M₁ M₂ : ℝ) : ℝ := ChainProof.RegDecouple.pvValue m
  (fun μ Λ M => valueReg (μ / m) (Λ / m) (M / m)) μ Λ M₁ M₂

variable {X : Params} {D : Ct}

/-- **The Pauli projection along the canonical pairs** at fixed regulators. -/
theorem tendsto_projected (h : Physical X) (hd : lower X D) (hγ : X.mγ ≤ X.m) :
    Tendsto (fun Q => 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 *
        Soft.projected amplitudeIVd X D Q) (𝓝[>] 0)
      (𝓝 (setIVdValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)) := by
  have h1 := tendsto_projected_of h (amplitudeIVd_law h hd) (shifts_quarter h)
    fun ε hε _ p' p => by
      funext μ
      ext α β
      exact amplitudeIVd_outer h hd hε p' p μ α β
  have h2 := linkProj_limitVertex h (c := fun _ => X.mγ / 4)
    (fun _ => ⟨by linarith [h.hγ], le_rfl⟩) hγ
  rw [setIVdValue, ← h2, div_eq_inv_mul (ChainProof.SetECtNumLink.linkProj _ _)]
  exact h1.const_mul _

/-- **The amplitude at fixed regulators.** At every pair of momenta on the mass shell with a small
momentum transfer the limit of the prescription exists, and its Pauli form factor is close to
`setIVdValue`. -/
theorem amplitudeIVd_value (h : Physical X) (hd : lower X D) (hγ : X.mγ ≤ X.m) {η : ℝ}
    (hη : 0 < η) :
    ∃ Q > 0, ∀ p' p, shell X.m Q p' p → (∃ V, Approaches (amplitudeIVd X D p' p) V) ∧
      ∀ V, Approaches (amplitudeIVd X D p' p) V → test X p' p V fun w =>
        ‖w - (setIVdValue X.m X.mγ X.Λ X.M₁ X.M₂ : ℂ)‖ < η := by
  have hN : 256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)))
      (pow_ne_zero _ (ofReal_ne_zero.2 h.he))
  have h1 := (tendsto_projected h hd hγ).const_mul (256 * (Real.pi : ℂ) ^ 8 / (X.e : ℂ) ^ 8)⁻¹
  simp only [inv_mul_cancel_left₀ hN] at h1
  have h2 := value_of_law h (amplitudeIVd_law h hd) h1 hη
  rwa [mul_inv_cancel_left₀ hN] at h2

theorem vertexValue_IVd (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    ChainPilot.KS.VertexValue amplitudeIVd P a1EightSetIVd :=
  vertexValue_of_regLimit he hm (v := setIVdValue)
    (fun _ _ h hd hγ _ hη => amplitudeIVd_value h hd hγ hη) (regLimitPV_IVd hm)

/-- **Group IV(d).** The diagrams with a light-by-light loop inside the open line have the
coefficient `a1EightSetIVd` of `(α/π)⁴`. -/
theorem isOrderNineLimit_IVd : IsOrderNineLimit (fun C g => IsSetIVd C g) a1EightSetIVd :=
  isOrderNineLimit_IVd_iff.2 vertexValue_IVd

/-- Group IV(d) has no other coefficient. -/
theorem coefficient_IVd_iff {A : ℝ} :
    IsOrderNineLimit (fun C g => IsSetIVd C g) A ↔ A = a1EightSetIVd :=
  ⟨fun h => h.unique isOrderNineLimit_IVd, fun h => h ▸ isOrderNineLimit_IVd⟩

end QED.FourLoop.InnerLight

end
