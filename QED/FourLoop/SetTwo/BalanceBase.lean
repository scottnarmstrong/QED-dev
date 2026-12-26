/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SoftSelected
public import QED.FourLoop.SetOne.CubicResolved
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The real part of the spectral integral in coefficient units
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.OrderNine QED.OrderNine.Campaign QED.OrderNine.Campaign.Soft
open QED.ChainPilot.KS (Physical)
open QFT.Corner (square J)
open QED.ChainPilot.Same.Folded (mass)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
noncomputable section
variable {P X : Params} {D : Ct} {T : ℝ} {v : ℝ × ℝ}

theorem pull (hp : Regulated P) (v : ℝ × ℝ) :
    reading P (Uniform.response P v) =
      Photon.adjusted P v * (64*Real.pi^6/P.e^6 * (extra P (mass v.1) (Local.fixed P)).re) := by
  have he := hp.he
  have hπ := Real.pi_ne_zero
  unfold reading Uniform.response Local.image
  rw [show ∀ x a b : ℂ, x * (a * (Unity.divisor P * b)) / Unity.divisor P =
    x * (a*b) from fun x a b => by have := Unity.divisor_ne hp; field_simp]
  simp only [Photon.alpha,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  field_simp
  ring

theorem normalized (hp : Physical P) (hd : lower P D) :
    Integrable (fun v => reading P (Uniform.response P v)) square ∧
    rawIIc P = ∫ v, reading P (Uniform.response P v) ∂square := by
  have h := (Uniform.exchange hp hd).1
  exact ⟨(h.div_const (Unity.divisor P)).re.const_mul _,by
    unfold rawIIc reading
    rw [integral_const_mul,←integral_div]
    congr 1
    exact (integral_re (h.div_const (Unity.divisor P))).symm⟩

def shell (P : Params) (v : ℝ × ℝ) := Photon.adjusted P v *
  (64*Real.pi^6/P.e^6 * (extra P (mass v.1) (Local.shell P)).re)

theorem split (hp : Physical P) (h : 0 < mass v.1) :
    Cubic.superposition P P v = reading P (Uniform.response P v) + shell P v := by
  have hx := hp.toRegulated
  rw [pull hx]
  simp only [Cubic.superposition,QFT.Fold.applyTo,Same.Folded.factor,
    ← Cubic.complete_extra hp.he hp.hm hp.hγ hp.hL h,Cubic.Sample.extra,
    Local.complete hx,Complex.add_re,shell,extra,Complex.sub_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    Photon.small,Photon.large,Photon.adjusted]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
end
