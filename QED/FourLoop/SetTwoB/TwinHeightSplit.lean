/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHeightCuts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Splitting the complete signed spectator including both subtraction orders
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

theorem as_site (R : ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) :
    correction R (photonD a b) = correction R (site (a^2) (b^2)) := by
  refine same (fun s hs => ?_) _
  rw [site_difference (sq_pos_of_pos ha) (sq_pos_of_pos hb) hs,photonD,one_div,one_div]
  rfl

theorem local_split (R : ℝ → ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    intervalSum (fun u v => correction R (photonD u v)) a b t := by
  have ha' := sq_pos_of_pos ha
  have hb' := sq_pos_of_pos hb
  have ht' := sq_pos_of_pos ht
  rw [intervalSum,as_site R ha ht,as_site R ha hb,as_site R hb ht,← Share.sub
    (site_good ha' ht') (site_good ha' hb')]
  refine same (fun s hs => ?_) _
  simp only [Pi.sub_apply,site_difference ha' ht' hs,site_difference ha' hb' hs,
    site_difference hb' ht' hs,sub_sub_sub_cancel_left]

theorem locus_split (P : Params) (hr : Curve C R) (ha : 0 < a) (hb : a ≤ b) (ht : a ≤ t) :
    locus R a t - locus R a b = locus R b t := by
  have hc := local_split R ha (ha.trans_le hb) (ha.trans_le ht)
  have hm := bare_split P hr ha hb ht
  unfold intervalSum at hc hm
  simp only [locus,← hc,← hm]
  ring

theorem sample_split (hp : Regulated P) (hT : 4 ≤ T) (hx : Photon.small P ≤ X)
    (hu : Photon.small P ≤ U) :
    sample P T X - sample P T U = locus (Share.weight P T) (√U) (√X) := by
  have ha : 0 < lo P := div_pos hp.hγ hp.hm
  have e : √(Photon.small P) = lo P := sqrt_sq ha.le
  rw [sample_eq hp T hx,sample_eq hp T hu]
  obtain ⟨C,hC⟩ := (ready hp hT).decay
  exact locus_split P hC ha (e ▸ sqrt_le_sqrt hu) (e ▸ sqrt_le_sqrt hx)

theorem zero (hp : Regulated P) (hT : 4 ≤ T) :
    sample P T (Photon.small P) = 0 := by
  have h := sample_split hp hT le_rfl le_rfl
  rw [sub_self] at h
  have e : √(Photon.small P) = lo P := sqrt_sq (div_nonneg hp.hγ.le hp.hm.le)
  rw [sample_eq hp T le_rfl,e]
  rw [e] at h
  exact h.symm
end
end QED.ChainPilot.Twin.Height
end
