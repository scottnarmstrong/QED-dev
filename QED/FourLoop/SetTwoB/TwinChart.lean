/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLight
public import QED.FourLoop.SetTwo.SolitarySymmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact fourth-power chart for the physical two-mass matrix element
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainProof.SetCRegDisp
variable {P X : Params}
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QFT.Fold.Extension (simple)

def withPhoton (P : Params) (p : Cut) := {P with mγ := p.1, Λ := p.2}

def withHeavy (P : Params) (a b c d : ℝ) := {P with M₁ := a, M₂ := b, c₁ := c, c₂ := d}

def stage (P : Params) (p : Cut) (v : ℝ × ℝ) :=
  16 * Solitary.symmetric (withPhoton P p) (mass v.1) (mass v.2) / (v.1*v.2)

theorem no_heavy (P : Params) (a b c d : ℝ) : stage (withHeavy P a b c d) = stage P := by
  rfl

theorem weight (P : Params) {u : ℝ} (hu : u ∈ J) :
    Photon.Distinct.density P u = 4 * profileAt P u / u := by
  have hp := hu.1
  rw [Photon.Distinct.density,simple]
  field_simp

theorem on_square (P : Params) :
    Solitary.balanced P =ᵐ[square]
      test (profileAt P) (profileAt P) (stage P (P.mγ,P.Λ)) := by
  filter_upwards [both] with v hv
  rw [Solitary.balanced,Photon.Distinct.weight,weight P hv.1,weight P hv.2,test,stage,
    show withPhoton P (P.mγ,P.Λ) = P from rfl]
  have h₁ := hv.1.1
  have h₂ := hv.2.1
  field_simp
  ring

theorem represent (hp : Physical P) :
    Integrable (test (profileAt P) (profileAt P) (stage P (P.mγ,P.Λ))) square ∧
    Solitary.full P = against (profileAt P) (stage P (P.mγ,P.Λ)) :=
  ⟨(Solitary.balanced_int hp).1.congr (on_square P),
    (Solitary.balanced_int hp).2.symm.trans (integral_congr_ae (on_square P))⟩
end
end QED.ChainPilot.Twin
end
