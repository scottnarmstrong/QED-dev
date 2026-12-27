/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Match both limits of the five-denominator tadpole
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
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

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open Drive (Factor additional mass spectral Growth)

theorem compare (P : Params) (T ε : ℝ) (k : Vec) :
    kkScl P.mγ P.Λ (mass P T/2) ε k = 4 * term P T ε (cv k) := by
  rw [kkScl_eq_prod,show 4 * (mass P T / 2)^2 = mass P T ^ 2 by ring]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,QED.ChainProof.SetCRegDisp.kkA,
    kkMass,kkWt,Matrix.cons_val_zero,
    Matrix.cons_val_succ,term,spectral,denC,dotC_cv]
  push_cast
  ring

def sample (P : Params) (T : ℝ) := ∫ x, term P T 0 (shifted P x)

theorem scalar_limit (hp : Regulated P) (ht : 4 ≤ T) :
    Tendsto (fun ε => QED.OneLoop.energyFirstIntegral (kkScl P.mγ P.Λ (mass P T/2) ε))
      (𝓝[>] 0) (𝓝 (4 * (zeta * sample P T))) := by
  have h := (((controlled hp ht).scale (Unity.rest_band hp)).scale 4).limit
  have he (ε : ℝ) : (fun x : E 1 => 4 * term P T ε (cv (x 0))) =
      fun x => kkScl P.mγ P.Λ (mass P T/2) ε (x 0) := funext fun x => (compare ..).symm
  have hx := volume_preserving_funUnique (Fin 1) Vec
  have hv : (∫ x : E 1, term P T 0 (mainLine P 1 x 0)) = sample P T :=
    hx.integral_comp' (fun x => term P T 0 (shifted P x))
  simp only [he,integralAtZero,pow_one,integral_const_mul,hv,
    jointEnergyFirstIntegral_one] at h
  rwa [mul_left_comm] at h

theorem tail_sample (hp : Regulated P) (ht : 4 ≤ T) :
    Axial.tail P T = Drive.jump P ^ 2 * sample P T := by
  rw [Axial.tail,sample,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hh : Ports.diff P 0 (shifted P x) = Drive.jump P *
      ((denC P.mγ 0 (shifted P x))⁻¹ * (denC P.Λ 0 (shifted P x))⁻¹) :=
    by
      let y : E 1 := fun _ => x
      have hy : Drive.Safe P 0 (mainLine P 1 y) := Drive.safe_final hp le_rfl y
      have e : mainLine P 1 y 0 = shifted P x := rfl
      rw [← e]
      exact Drive.resolvent 0 hy
  dsimp only
  rw [radial,hh,term,Drive.spectral_zero hp (large hp ht)]
  ring
end
end QED.ChainPilot.Twin.Ward.Link
end
