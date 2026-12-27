/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuity of the two tests at equal masses, including the radial derivative
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Share
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

theorem one_lim (ha : 0 < a) (hs : 0 ≤ s) :
    Tendsto (fun b => one b s) (𝓝[>] a) (𝓝 (one a s)) :=
  ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_add s).inv₀ (by dsimp; linarith)

theorem two_lim (R : ℝ → ℝ) (ha : 0 < a) :
    Tendsto (fun b => correction R (two a b)) (𝓝[>] a) (𝓝 (correction R (two a a))) := by
  refine stable (Z:=fun b => two a b) (C:=3*cost a) R ?_
    (fun _ hs => (one_lim ha hs).const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
    exact two_bound ha le_rfl hb.le
  intro s hs
  rw [(two_deriv ha ha hs.le).deriv]
  have ht := one_lim ha hs.le
  refine (((ht.const_add _).neg).mul (ht.const_mul _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
  exact (two_deriv ha (ha.trans hb) hs.le).deriv.symm

theorem three_lim (R : ℝ → ℝ) (ha : 0 < a) :
    Tendsto (fun b => correction R (three a b)) (𝓝[>] a) (𝓝 (correction R (three a a))) := by
  refine stable (Z:=fun b => three a b) (C:=3*(cost a*a⁻¹)) R ?_
    (fun _ hs => ((one_lim ha hs).const_mul _).mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
    exact three_bound ha le_rfl hb.le
  intro s hs
  rw [(three_deriv ha ha hs.le).deriv]
  have ht := one_lim ha hs.le
  refine ((((ht.const_add _).add_const _).neg).mul ((ht.const_mul _).mul_const _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
  exact (three_deriv ha (ha.trans hb) hs.le).deriv.symm
end
end QED.ChainPilot.Twin.Share
end
