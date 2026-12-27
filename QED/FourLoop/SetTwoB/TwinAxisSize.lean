/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two powers of decay at the shifted electron pole
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

theorem grow (hp : Regulated P) (q : CVec) {d : ℕ} (h : Drive.Growth d F) :
    Order d (fun x => F (q + shifted P x)) := by
  obtain ⟨C,hC,hf⟩ := h.price
  let B := 7 + |radius P| + ‖q‖
  refine ⟨h.diff.continuous.comp (continuous_const.add (Tube.turn_cont _)),C*B^d,
    by unfold B; positivity,fun x => ?_⟩
  have hn : 1 + ‖q + shifted P x‖ ≤ B * (1+‖x‖) := by
    have hs : 1 + ‖shifted P x‖ ≤ (7 + |radius P|) * (1 + ‖x‖) :=
      Tube.size (room hp).1 (in_room hp) _
    unfold B
    linarith only [hs,norm_add_le q (shifted P x),mul_nonneg (norm_nonneg q) (norm_nonneg x)]
  rw [zpow_natCast,mul_assoc,← mul_pow]
  exact (hf _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn d) hC)

theorem bare (hp : Regulated P) {d : ℕ} (h : Drive.Growth d F) :
    Order d (fun x => F (shifted P x)) := by simpa using grow hp 0 h

theorem coordinate (hp : Regulated P) (i : Id) :
    Order 1 (fun x => shifted P x i) := bare hp (Drive.Growth.coord i)

theorem mass_cost (hp : Regulated P) (hv : |p 0-P.m| < Marked.Coil.delta P / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1+‖x‖)^2 ≤ C * ‖denC P.m 0 (cv p + shifted P x)‖ := by
  let b := p 0 - Marked.Coil.delta P
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hv
  obtain ⟨hδ,hm,_⟩ := width hp
  have ha : |b| < P.m := abs_lt.mpr (by unfold b; constructor <;> linarith)
  have hb : b^2 < (1-sq3 0)*P.m^2 := by
    simpa [sq3,sq_abs] using pow_lt_pow_left₀ ha (abs_nonneg _) (show 2 ≠ 0 by decide)
  obtain ⟨δ,hδ,h₁,h⟩ := spatial_margin hp.hm hb (Fin.tail p)
  refine ⟨18/δ,by positivity,fun x => ?_⟩
  have he : cv p + shifted P x =
      mk (zeta * x 0 + b) (Fin.tail x + Fin.tail p) := by
    ext i
    fin_cases i <;> simp [cv,shifted,turn,Fin.tail,b]
    all_goals ring
  have hg := h (Fin.tail x)
  simp only [project,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hg
  rw [he]
  simpa [pack] using space_bound hδ h₁ hg (le_refl 0) (le_refl _) (x 0)
end
end QED.ChainPilot.Twin.Ward.Axial
end
