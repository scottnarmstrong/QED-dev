/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixReading
public import QED.FourLoop.SetTwo.HostMixAxis
public import QED.FourLoop.SetOne.InsertModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

import Mathlib.Tactic.LinearCombination
/-!
# All three on-shell spectra with their original heavy-mass coefficients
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
open QED.ChainPilot.Insert (amplitude profile profile_spec spectral_size damped_profile supported)
open QFT.Corner (μ J inside mass_meas mass_lower)
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS

def ratio (P : Params) (M : ℝ) := M^2/P.m^2

def reference (P : Params) (z : ℂ) :=
  lift P 1 z + ((P.c₁:ℂ)*lift P (ratio P P.M₁) z + (P.c₂:ℂ)*lift P (ratio P P.M₂) z)

theorem ratio_ge (hp : Regulated P) {M : ℝ} (h : P.m < M) : 1 ≤ ratio P M :=
  (one_le_div (pow_pos hp.hm _)).mpr (pow_le_pow_left₀ hp.hm.le h.le 2)

theorem eligible_ref (hp : Regulated P) : Resolvent.Fits P (reference P) :=
  (fits hp le_rfl).add (((fits hp (ratio_ge hp hp.h₁)).scale P.c₁).add
    ((fits hp (ratio_ge hp hp.h₂)).scale P.c₂))

theorem reference_value (hp : Physical P) :
    Frame.formula P (reference P) = Insert.testValue P P := by
  have h := hp.toRegulated
  have hr := Frame.closed hp
  have ha := ratio_ge h hp.h₁
  have hb := ratio_ge h hp.h₂
  have hl := (fits h ha).scale P.c₁
  have hk := (fits h hb).scale P.c₂
  unfold reference
  rw [hr.plus (fits h le_rfl) (hl.add hk),hr.plus hl hk,hr.real (fits h ha) _,
    hr.real (fits h hb) _,reading hp le_rfl,reading hp ha,reading hp hb]
  rfl

theorem axis_model (hp : Regulated P) (hq : 0 ≤ q) :
    units P * (reference P ↑(P.m^2*q : ℝ)).re =
      16*π^4*(Insert.limitModel P P.M₁ P.M₂ P.c₁ P.c₂ q).re := by
  rw [Insert.model hp.he hp.hm hp.h₁ hp.h₂ hp.ha hp.hb hq,reference,axis hp le_rfl hq,
    axis hp (ratio_ge hp hp.h₁) hq,axis hp (ratio_ge hp hp.h₂) hq]
  simp only [add_re,re_ofReal_mul,ofReal_re,ratio]
  rw [mul_div_cancel₀ _ (by positivity : (16:ℝ)*π^4 ≠ 0)]
  linear_combination (amplitude 1 q + (P.c₁*amplitude (P.M₁^2/P.m^2) q +
    P.c₂*amplitude (P.M₂^2/P.m^2) q)) * strength_cancel hp
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
