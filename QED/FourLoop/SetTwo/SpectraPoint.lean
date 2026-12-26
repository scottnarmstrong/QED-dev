/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Write the dispersive line with its dimensionless spectral mass
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

variable {q : ℂ} {u : ℝ}

def pole (q : ℂ) (T : ℝ) := q/(q+(T:ℂ))

theorem pole_eq (q : ℂ) (hu : u ∈ J) :
    pole q (mass u) = (u:ℂ)^4 * frac q u := by
  have hn := ofReal_ne_zero.mpr hu.1.ne'
  rw [pole,mass,ofReal_div,ofReal_pow,ofReal_ofNat,← div_one q,
    show q/1 + 4/(u:ℂ)^4 = (q*(u:ℂ)^4+4)/(u:ℂ)^4 by field_simp]
  rw [div_one,div_div_eq_mul_div,frac,mul_div_assoc',mul_comm]

theorem pole_bound (hq : q ∈ region) (hu : u ∈ J) :
    ‖pole q (mass u)‖ ≤ 5 := by
  rw [pole_eq q hu,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hu.1]
  exact frac_cancel hq hu

theorem at_mass (P : Params) (q : ℂ) (v : ℝ × ℝ) (hv : v.1 ∈ J) :
    QFT.Fold.Extension.sample (profileAt P) q v =
      (adjusted P v:ℂ) * pole q (mass v.1) := by
  have hn := ofReal_ne_zero.mpr hv.1.ne'
  rw [pole_eq q hv,adjusted,QFT.Fold.Extension.sample,QFT.Fold.Extension.response,
    ofReal_div,ofReal_pow]
  field_simp
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
