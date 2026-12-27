/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardOdd
public import QED.FourLoop.SetTwo.DistinctFraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Off-pole and decay estimates for a longitudinal photon
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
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

def radius (P : Params) := 4 * Marked.Coil.delta P

theorem room (hp : Regulated P) : 0 < radius P ∧ radius P ≤ P.m ∧
    radius P ≤ P.mγ ∧ radius P ≤ P.Λ := by
  obtain ⟨ha,hb,hc⟩ := width hp
  obtain ⟨hd,he⟩ := le_min_iff.mp hc
  unfold radius
  exact ⟨by positivity,by linarith,by linarith,by linarith⟩

theorem in_room (hp : Regulated P) : |-Marked.Coil.delta P| < radius P / 2 := by
  have h := (width hp).1
  rw [abs_neg,abs_of_pos h,radius]
  linarith

def radial (P : Params) (T : ℝ) (k : CVec) :=
  Ports.diff P 0 k ^ 2 * Photon.pole (Photon.scale P k) T

theorem radial_neg (P : Params) (T : ℝ) (k : CVec) : radial P T (-k) = radial P T k := by
  simp only [radial,Ports.diff,denC,Photon.scale,Photon.dot_neg]

theorem pole_bound (hp : Regulated P) (ht : 4 ≤ T) (hb : |b| < radius P/2) (x : Vec) :
    Photon.scale P (turn b x) + (T:ℂ) ≠ 0 ∧
    ‖Photon.pole (Photon.scale P (turn b x)) T‖ ≤ 7 := by
  have h : -1 < height (Photon.scale P (turn b x)) := by
    refine Photon.valid hp.hm ?_ (Fin.tail x)
    apply Tube.in_strip (m:=P.m)
    exact hb.trans_le (div_le_div_of_nonneg_right (room hp).2.1 zero_le_two)
  exact Photon.no_pole (by linarith) (by linarith)

theorem smooth (hp : Regulated P) (ht : 4 ≤ T) (hb : |b| < radius P/2) (x : Vec) :
    DifferentiableAt ℂ (radial P T) (turn b x) := by
  have hr := room hp
  have hc : DifferentiableAt ℂ (Photon.scale P) (turn b x) := by
    change DifferentiableAt ℂ (fun k => dotC k k / (P.m:ℂ)^2) _
    simp only [div_eq_mul_inv]
    exact (differentiable_dotC (turn b x)).mul_const _
  have hd : DifferentiableAt ℂ (Ports.diff P 0) (turn b x) :=
    (differentiableAt_inv_denC _ _ differentiableAt_id
      (Tube.nonzero hr.1 hb x le_rfl hr.2.2.1)).sub
      (differentiableAt_inv_denC _ _ differentiableAt_id
        (Tube.nonzero hr.1 hb x le_rfl hr.2.2.2))
  refine (hd.pow 2).mul ?_
  simp only [Photon.pole, div_eq_mul_inv]
  exact hc.mul ((hc.add_const (T:ℂ)).inv (pole_bound hp ht hb x).1)

def price (P : Params) :=
  (‖(P.Λ:ℂ)^2 - (P.mγ:ℂ)^2‖ * (18 / Tube.margin (radius P))^2)^2 * 7

theorem price_nn (P : Params) : 0 ≤ price P := by unfold price; positivity

theorem radial_bound (hp : Regulated P) (ht : 4 ≤ T) (hb : |b| < radius P/2) (x : Vec) :
    ‖radial P T (turn b x)‖ ≤ price P * jb 8 x := by
  let k := turn b x
  have hr := room hp
  have hd := Tube.margin_pos hr.1
  have h₁ := Tube.nonzero hr.1 hb x (le_refl (0:ℝ)) hr.2.2.1
  have h₂ := Tube.nonzero hr.1 hb x (le_refl (0:ℝ)) hr.2.2.2
  have he : Ports.diff P 0 k = ((P.Λ:ℂ)^2 - (P.mγ:ℂ)^2) *
      ((denC P.mγ 0 k)⁻¹ * (denC P.Λ 0 k)⁻¹) := by
    unfold Ports.diff k
    field_simp [h₁,h₂]
    unfold denC
    ring
  have h (M : ℝ) (hM : radius P ≤ M) : ‖(denC M 0 k)⁻¹‖ ≤
      18 / Tube.margin (radius P) * ((1+‖x‖)^2)⁻¹ :=
    inverse_rule (by positivity) (Tube.denominator hr.1 hb x le_rfl hM)
  have hD := mul_le_mul (h _ hr.2.2.1) (h _ hr.2.2.2) (norm_nonneg _) (by positivity)
  rw [radial,norm_mul,norm_pow,he,norm_mul,norm_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hD (norm_nonneg _)) 2)
    (pole_bound hp ht hb x).2 (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold price jb
  simp only [← inv_pow]
  ring
end
end QED.ChainPilot.Twin.Ward
end
