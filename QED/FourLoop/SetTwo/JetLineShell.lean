/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineCounterterms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The self-energy subtraction as a closed real linear test
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

open Tube.Second (threshold threshold_pos)

open QED.ChainProof.SetCRegDisp (vpPhotonT)
variable {J : (ℝ → ℝ) → ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.UnitSCLimit
variable {T : ℝ}

def share (P : Params) (f : ℂ → ℂ) :=
  (oneLoopF2 P.m P.mγ - oneLoopF2 P.m P.Λ) * seShellSlope (radial P f) P.m / 2 -
    dVm P.m P.mγ P.Λ * seShellVal (radial P f) P.m

theorem share_rule (hp : Regulated P) : Resolvent.Rule P (share P) := by
  constructor
  · intro f g hf hg
    have hr : radial P (fun z => f z + g z) = radial P f + radial P g := by
      funext x
      simp only [radial,Pi.add_apply,Complex.add_re,mul_add,add_mul]
    obtain ⟨_,hf⟩ := hf.1
    obtain ⟨_,hg⟩ := hg.1
    simp only [share,hr,(hf.envelope hp).sum_slope (hg.envelope hp),
      (hf.envelope hp).sum_value (hg.envelope hp)]
    ring
  · intro f _ c
    have hr : radial P (fun z => c * f z) = c • radial P f := by
      funext x
      simp only [radial,re_ofReal_mul,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [share,hr,scale_slope,scale_value]
    ring
  · intro Y f B h _ _
    exact ((((h.varies hp).slope P.m).const_mul _).div_const _).sub
      (((h.varies hp).value P.m).const_mul _)

theorem share_pole (hp : Regulated P) (T : ℝ) :
    share P (Single.signal P T) =
      kerRe P (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (uSF P) P.mγ P.Λ T := by
  have h := fun u => radial_signal hp T (x := u)
  have hv : seShellVal (radial P (Single.signal P T)) P.m = seShellVal (Balance.single P T) P.m := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [tail_eq h (shellArg_nonneg P.m hx)]
  have hs : seShellSlope (radial P (Single.signal P T)) P.m =
      seShellSlope (Balance.single P T) P.m := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have ha := shellArg_nonneg P.m hx
    simp only [tail_eq h ha,h _ ha]
  rw [share,kerRe_uSF_eq P hp.he hp.hm hp.hγ hp.hΛ,hv,hs]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
