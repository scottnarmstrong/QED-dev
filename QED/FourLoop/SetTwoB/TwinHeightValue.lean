/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHeightSplit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The complete centered host is uniformly bounded over the full spectator half-line
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Height
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

open Ward Ward.Host
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QED.OrderNine (Regulated)
open SpectralLift (restore)

open Share
open SpectralLift.Damped

theorem long (hr : Ready T R) (ht : 4 ≤ T) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 1 ≤ b) :
    |locus R a b| ≤ allowance / √T := by
  let P : Params := {OrderNine.unit with mγ := a, Λ := b}
  have hm : 0 < P.m := zero_lt_one
  have hl : lo P = a := div_one _
  have hh : hi P = b := div_one _
  rw [← hl,← hh,locus_eq (P:=P) R hm (hl.symm ▸ ha) (by rw [hl,hh];exact ha1.trans hb)]
  exact Centered.host_bound hr ht hm (by rwa [hl]) (by rwa [hl]) (by rwa [hh])

theorem height (hp : Regulated P) (ht : 4 ≤ T) (ha : lo P ≤ 1) (hx : Photon.small P ≤ X) :
    |sample P T X| ≤ (2*allowance)/√T := by
  have hl : 0 < lo P := div_pos hp.hγ hp.hm
  have h₁ : Photon.small P ≤ 1 := by change lo P^2 ≤ 1; nlinarith
  have h := sample_ge_one (X:=1) hp ht ha le_rfl
  rw [mul_div_assoc]
  rcases le_total 1 X with hy | hy
  · exact (sample_ge_one hp ht ha hy).trans (by linarith [abs_nonneg (sample P T 1)])
  have h₂ := sample_split hp ht h₁ hx
  have hs := long (ready hp ht) ht (sqrt_pos.mpr ((Probe.positive hp).trans_le hx))
    (show √X ≤ 1 by simpa using sqrt_le_sqrt hy) (b:=1) le_rfl
  rw [Real.sqrt_one] at h₂
  rw [← h₂] at hs
  have hΔ := abs_sub_le (sample P T X) (sample P T 1) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at hΔ
  linarith
end
end QED.ChainPilot.Twin.Height
end
