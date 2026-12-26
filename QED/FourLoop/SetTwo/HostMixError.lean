/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The real residual is a single two-loop polarization error between regulated photons
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
noncomputable section
variable {P : Params} {f g : ℂ → ℂ} {G : Reader} {C B x y z a b s t q : ℝ}
variable {F : ℝ → ℂ → ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {u w : Ω → ℝ}

open QED.TwoLoop.UnitVPLink QED.ChainProof.SetANestedAt QED.ChainProof.SetCRegDisp

def error (P : Params) (q : ℝ) :=
  16*π^4 * ((KS.pol P P (P.m^2*q)).re -
    (Insert.limitModel P P.M₁ P.M₂ P.c₁ P.c₂ q).re)

def photonError (P : Params) (q : ℝ) :=
  if 0 < q then error P q * q * photonD (lo P) (hi P) q ^ 2 else 0

theorem normalized (hp : Regulated P) :
    Frame.normalize P (residual P) = photonError P := by
  funext q
  have hm := hp.hm
  rw [Frame.normalize,residual,Pi.sub_apply,line,setAR,radial,photonError]
  by_cases hq : 0 < q
  · have hs : 0 < P.m^2*q := by positivity
    rw [ite_eq_left hs,max_eq_left hs.le,axis_model hp hq.le,ite_eq_left hq,
      error,KS.pol,← Complex.ofReal_pow,Complex.div_ofReal_re,Frame.scaleD hp,units]
    ring
  have hs : P.m^2*q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hq)
  simp [hq,not_lt.mpr hs,max_eq_right hs]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
