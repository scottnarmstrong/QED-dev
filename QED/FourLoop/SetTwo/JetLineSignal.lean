/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLinePlane
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact mass rescaling on a single pole, including the coupling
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

theorem photon_eq (_hp : Regulated P) (hs : 0 < s) :
    photon P s = (photonD (lo P) (hi P) s : ℂ) := by
  have h : (s:ℂ)+(lo P^2:ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < s + lo P^2 by positivity).ne'
  have k : (s:ℂ)+(hi P^2:ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < s + hi P^2 by positivity).ne'
  rw [photon,gap,photonD,ofReal_sub,ofReal_sub,ofReal_div,ofReal_div,ofReal_one,
    ofReal_add,ofReal_add]
  field_simp
  ring

theorem shape_eq (hp : Regulated P) (hs : 0 < s) :
    shape P f s =
      units P * (f (↑(P.m ^ 2 * s : ℝ))).re * s * photonD (lo P) (hi P) s ^ 2 := by
  rw [shape,along,field,photon_eq hp hs,← ofReal_pow,← ofReal_mul,
    re_mul_ofReal,re_mul_ofReal,re_ofReal_mul]

theorem signal_eq (hp : Regulated P) (T s : ℝ) :
    signal P T ↑(P.m^2 * s : ℝ) = ((strength P * (s/(s+T)) : ℝ):ℂ) := by
  have he : P.m ^ 2 * s / (P.m ^ 2 * s + P.m ^ 2 * T) = s / (s+T) := by
    rw [← mul_add,mul_div_mul_left _ _ (pow_ne_zero 2 hp.hm.ne')]
  rw [signal,simple,← ofReal_add,← ofReal_div,he,ofReal_mul]

open QED.ChainProof.SetCRegDisp (vpPhotonT)

theorem shape_signal (hp : Regulated P) (T : ℝ) :
    EqOn (shape P (signal P T)) (vpPhotonT 1 (lo P) (hi P) T) (Ioi (0:ℝ)) := by
  intro s hs
  rw [shape_eq hp hs,signal_eq hp,ofReal_re,← mul_assoc,strength_cancel hp,vpPhotonT]
  simp only [one_pow,mul_one,one_mul,div_eq_mul_inv]
  ring

theorem slope_signal (hp : Regulated P) (T : ℝ) (hs : 0 < s) :
    deriv (shape P (signal P T)) s = deriv (vpPhotonT 1 (lo P) (hi P) T) s :=
  Filter.EventuallyEq.deriv_eq ((lt_mem_nhds hs).mono fun _ hx => shape_signal hp T hx)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end
