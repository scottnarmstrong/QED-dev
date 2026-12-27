/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardMoment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Spectator electron integrability for the four factorized terms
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

theorem gap_cost (hp : Regulated P) (hv : |p 0-P.m| < Marked.Coil.delta P / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, denC P.m 0 (cv p + shifted P x) ≠ 0 ∧
      ‖(denC P.m 0 (cv p + shifted P x))⁻¹‖ ≤ C := by
  let a := p 0 - Marked.Coil.delta P
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hv
  obtain ⟨hδ,hm,_⟩ := width hp
  have ha : |a| < P.m := abs_lt.mpr (by unfold a; constructor <;> linarith)
  have hpos : 0 < P.m^2-a^2 := by
    have hs := pow_lt_pow_left₀ ha (abs_nonneg _) (show 2 ≠ 0 by decide)
    rw [sq_abs] at hs
    exact sub_pos.mpr hs
  refine ⟨6/(P.m^2-a^2),by positivity,?_⟩
  intro x
  have he : cv p + shifted P x =
      mk (zeta * x 0 + a) (Fin.tail p + Fin.tail x) := by
    ext i
    fin_cases i <;> simp [cv,shifted,turn,Fin.tail,a]
    ring
  have hc : P.m^2 - a^2 ≤ 6 * ‖denC P.m 0 (cv p + shifted P x)‖ := by
    rw [he,pole_eq]
    have h := outer_bound (le_refl 0) (sq3 (Fin.tail p + Fin.tail x) + P.m^2) a (x 0)
    linarith only [h,sq3_nonneg (Fin.tail p + Fin.tail x),sq_nonneg (x 0)]
  have hn : denC P.m 0 (cv p + shifted P x) ≠ 0 := by
    intro h
    rw [h,norm_zero,mul_zero] at hc
    exact not_le.mpr hpos hc
  refine ⟨hn,?_⟩
  rw [norm_inv,← one_div,div_le_div_iff₀ (norm_pos_iff.mpr hn) hpos,one_mul]
  exact hc

def occupied (P : Params) (T : ℝ) (p : Vec) (i j : Id) (x : Vec) :=
  radial P T (shifted P x) * S P.m (cv p + shifted P x) i j

theorem occupied_int (hp : Regulated P) (ht : 4 ≤ T)
    (hv : |p 0-P.m| < Marked.Coil.delta P / 2) (i j : Id) :
    Integrable (occupied P T p i j) := by
  obtain ⟨C,hC,h⟩ := gap_cost hp hv
  obtain ⟨L,hL,hg⟩ := (Drive.Growth.num P.m i j).price
  have hr := (room hp).1
  have h0 := price_nn P
  let B := ‖cv p‖ + (7+|radius P|)
  have hc : Continuous (occupied P T p i j) := by
    have hw : Continuous (shifted P) := Tube.turn_cont _
    have hD : Continuous (fun x => (denC P.m 0 (cv p + shifted P x))⁻¹) := by
      refine Continuous.inv₀ ?_ (fun x => (h x).1)
      exact ((differentiable_dotC.continuous.comp (continuous_const.add hw)).add
        continuous_const).sub continuous_const
    have hq : Continuous (fun x => radial P T (shifted P x)) :=
      continuous_iff_continuousAt.2 fun x =>
        (smooth hp ht (in_room hp) x).continuousAt.comp (f:=shifted P) hw.continuousAt
    exact hq.mul (hD.mul ((Drive.Growth.num P.m i j).diff.continuous.comp
      (continuous_const.add hw)))
  refine ((integrable_jb le_rfl).const_mul (price P*(C*(L*B)))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hB : 0 ≤ B := by unfold B; positivity
  have hn : 1+‖cv p + shifted P x‖ ≤ B * (1+‖x‖) := by
    have hs : 1 + ‖shifted P x‖ ≤ (7 + |radius P|) * (1 + ‖x‖) :=
      Tube.size hr (in_room hp) _
    unfold B
    linarith only [hs,norm_add_le (cv p) (shifted P x),mul_nonneg (norm_nonneg (cv p))
      (norm_nonneg x)]
  have hl := hg (cv p+shifted P x)
  rw [pow_one] at hl
  have hv' := hl.trans (mul_le_mul_of_nonneg_left hn hL)
  have hd := mul_le_mul (h x).2 hv' (norm_nonneg _) hC
  rw [occupied,S,epC,Matrix.smul_apply,smul_eq_mul,norm_mul,norm_mul]
  refine (mul_le_mul (radial_bound hp ht (in_room hp) x) hd (by positivity)
    (mul_nonneg h0 (by unfold jb; positivity))).trans ?_
  convert mul_le_mul_of_nonneg_left (drop_three x)
    (show 0 ≤ price P*(C*(L*B)) by positivity) using 1
  ring
end
end QED.ChainPilot.Twin.Ward
end
