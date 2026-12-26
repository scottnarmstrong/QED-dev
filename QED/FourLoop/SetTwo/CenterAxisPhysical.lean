/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CenterAxisBound
public import QED.FourLoop.SetTwo.RayErrorCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Remove the photon regulators in the physical II(a) discrepancy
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

variable {ψ : ℝ → ℝ}
open QED.TwoLoop.UnitLLink

open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose

open SpectralLift

open Damped.Ray (Fermions photons atPair ready)
open QED.OrderNine QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Marked.Coil.Panel.Ports

/-- At fixed fermion masses, let the light and heavy photon cutoffs move independently. -/
theorem discrepancy_zero (hp : Fermions P) :
    Tendsto (fun p => discrepancy (atPair P p)) photons (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := (2389 + Damped.crossCost)/2
  let t := 2 + |K|/ε
  have ht : 2 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < t := by linarith only [ht]
  have hT : 4 ≤ t^2 := by nlinarith only [ht]
  have he : K / √(t^2) < ε := by
    rw [Real.sqrt_sq ht'.le,div_lt_iff₀ ht']
    calc
      _ ≤ |K| := le_abs_self _
      _ < ε * t := by
        unfold t
        rw [mul_add,mul_div_cancel₀ _ hε.ne']
        exact lt_add_of_pos_left _ (by positivity)
  filter_upwards [ready hp (sq_pos_of_pos ht'), Damped.Ray.range (R := P.m) hp.hm] with p h hpair
  rw [Real.dist_eq,sub_zero,discrepancy]
  exact (host_bound (P := atPair P p) h hT hp.hm (div_pos hpair.1 hp.hm)
    ((div_le_one hp.hm).2 hpair.2.1.le) ((one_le_div hp.hm).2 hpair.2.2.le)).trans_lt he

/-- The photon thresholds may depend on both fermion masses and both weights. -/
theorem uniform : SpectralLift.Bound 0 := by
  intro P he hm η hη
  refine ⟨P.m,?_⟩
  intro M N c d hM hN _ _ hc hd
  let X := { P with M₁ := M, M₂ := N, c₁ := c, c₂ := d }
  have hf : Fermions X := ⟨he,hm,hM,hN,hc,hd⟩
  obtain ⟨δ,hδ,L,hL⟩ := exists_of_eventually_regRange
    (Metric.tendsto_nhds.1 (discrepancy_zero hf) η hη)
  refine ⟨δ,hδ,L,?_⟩
  intro u v hu _ hud hLv
  have h := hL u v hu hud hLv
  rw [Real.dist_eq,sub_zero] at h
  rw [add_zero]
  exact h

/-- The scalar dispersion integral is the physical value of the full
36-diagram II(a) block, with its specified counterterm transfer. -/
theorem physical {σ : Scheme} (hg : Single.Sends σ) :
    Block (Single.contribution σ) QFT.Corner.result :=
  SpectralLift.done hg uniform
end
end QED.ChainPilot.Centered
end
