/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisLaw
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two contour weights for a single Ward contraction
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

theorem resolvent (hp : Regulated P) (ht : 4 ≤ T) :
    Invariant P 0 0 (fun x => Photon.pole (Photon.scale P (shifted P x)) T) := by
  let M := P.m * Real.sqrt T
  have he : radius P ≤ M := by
    have h : 1 ≤ Real.sqrt T := by
      simpa using Real.sqrt_le_sqrt (show 1 ≤ T by linarith)
    exact (room hp).2.1.trans (le_mul_of_one_le_right hp.hm.le h)
  refine ((Invariant.square hp 0).mul (Invariant.inv_den (light hp he))).eq ?_
  intro x
  have hm : (P.m:ℂ)^2 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr hp.hm.ne')
  have hs : (M:ℂ)^2 = (P.m:ℂ)^2 * T := by
    unfold M
    rw [← ofReal_pow,mul_pow,Real.sq_sqrt (by linarith)]
    push_cast
    rfl
  simp only [Photon.pole,Photon.scale,Q,lawDen,denC,zero_add,ofReal_zero,zero_mul,
    sub_zero,hs,← div_eq_mul_inv]
  rw [← mul_div_mul_left _ _ hm]
  rw [mul_add,mul_div_cancel₀ _ hm]

theorem difference (hp : Regulated P) :
    Invariant P 0 (-4) (fun x => Ports.diff P 0 (shifted P x)) := by
  have hu := light hp (room hp).2.2.1
  have hv := light hp (room hp).2.2.2
  refine (((Invariant.inv_den hu).mul (Invariant.inv_den hv)).left
    ((P.Λ:ℂ)^2 - (P.mγ:ℂ)^2)).eq ?_
  intro x
  have he (M) : lawDen 0 M P x = denC M 0 (shifted P x) := by simp [lawDen]
  unfold Ports.diff
  rw [← he,← he]
  field_simp [hu.ne x,hv.ne x]
  simp only [lawDen,denC]
  ring

theorem weight (hp : Regulated P) (ht : 4 ≤ T) :
    Invariant P 0 (-8) (fun x => radial P T (shifted P x)) := by
  have hd := difference hp
  exact ((hd.mul hd).mul (resolvent hp ht)).eq fun x => by simp only [radial,pow_two]

def metric (P : Params) (T : ℝ) (v : CVec) := radial P T v * dotC v v

theorem metric_weight (hp : Regulated P) (ht : 4 ≤ T) :
    Invariant P 0 (-6) (fun x => metric P T (shifted P x)) := by
  refine ((weight hp ht).mul (Invariant.square hp 0)).eq ?_
  simp [metric,Q]
end
end QED.ChainPilot.Twin.Ward.Axial
end
