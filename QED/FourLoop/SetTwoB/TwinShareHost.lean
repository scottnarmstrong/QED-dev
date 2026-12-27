/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An ordinary spectator with the four local readings is the centered host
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

open Ward Ward.Host
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QED.OrderNine (Regulated)
open SpectralLift (restore)

def locus (R : ℝ → ℝ) (a b : ℝ) :=
  bareValue a b R + correction R (photonD a b)

theorem locus_eq (R : ℝ → ℝ) (hm : 0 < P.m) (ha : 0 < lo P) (hb : lo P ≤ hi P) :
    locus R (lo P) (hi P) = Frame.host P (restore P R) := by
  obtain ⟨hq,hw,hv,hs⟩ := Site.four ha hb
  dsimp only [locus,bareValue,correction,credit,Frame.host]
  rw [Centered.normalize_restore hm,Centered.restored_val hm,Centered.restored_slope hm,
    Centered.value_as_val,Centered.mass_as_val,oneLoopF2_eq_one_div hm,
    oneLoopF2_eq_one_div (μ:=P.Λ) hm,hq,hw,hv,hs]
  unfold dVm lo hi
  ring

def sample (P : Params) (T : ℝ) :=
  center (Photon.small P) (weight P T) (Probe.realSample P T)

theorem sample_eq (hp : Regulated P) (T : ℝ) (hx : Photon.small P ≤ X) :
    sample P T X = locus (weight P T) (lo P) (√X) := by
  have hs := Probe.positive hp
  have hx' := hs.trans_le hx
  have hi : ∀ s, 0 ≤ s → site (Photon.small P) X s = photonD (lo P) (√X) s := by
    intro s hz
    rw [site_difference hs hx' hz,photonD,sq_sqrt hx'.le,one_div,one_div]
    rfl
  exact congrArg ((Probe.realSample P T X)+·) (same hi _)

theorem sample_host (hp : Regulated P) (T : ℝ) (hx : Photon.small P ≤ X) :
    sample P T X =
      Frame.host (high P (Probe.energy P X))
        (restore (high P (Probe.energy P X)) (weight P T)) := by
  let D := high P (Probe.energy P X)
  have he : hi D = √X := mul_div_cancel_left₀ _ hp.hm.ne'
  have hl : lo P ≤ hi D := calc
    lo P = √(Photon.small P) := (sqrt_sq (div_nonneg hp.hγ.le hp.hm.le)).symm
    _ ≤ √X := sqrt_le_sqrt hx
    _ = hi D := he.symm
  rw [sample_eq hp T hx,← he]
  exact locus_eq (P:=D) _ hp.hm (div_pos hp.hγ hp.hm) hl
end
end QED.ChainPilot.Twin.Share
end
