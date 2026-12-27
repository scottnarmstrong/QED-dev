/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardBase
public import QED.FourLoop.PowerCounting.PolarDrift
public import QED.ChainProof.SetCRegDispCtLoBCU
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Ward factors on the displaced contour at zero prescription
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

def S (m : ℝ) (v : CVec) := epC m 0 v

theorem left_inverse (h : denC m 0 k ≠ 0) : companion m k * S m k = 1 := by
  rw [S,epC,Matrix.mul_smul,companion_prod,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem right_inverse (h : denC m 0 k ≠ 0) : S m k * companion m k = 1 := by
  rw [S,epC,Matrix.smul_mul,num_prod,smul_smul,inv_mul_cancel₀ h,one_smul]

theorem diff_K (m : ℝ) (k l : CVec) :
    slashC k = companion m (l+k) - companion m l := by
  rw [companion,companion,slash_add_complex]
  abel

theorem gap (h : denC m 0 l ≠ 0) (h' : denC m 0 (l+k) ≠ 0) :
    S m l * slashC k * S m (l+k) = S m l - S m (l+k) ∧
    S m (l+k) * slashC k * S m l = S m l - S m (l+k) := by
  rw [diff_K m k l]
  constructor
  · rw [Matrix.mul_sub,Matrix.sub_mul,right_inverse h,mul_assoc,left_inverse h',
      one_mul,mul_one]
  rw [Matrix.mul_sub,Matrix.sub_mul,right_inverse h',mul_assoc (S m (l+k)),
      left_inverse h,one_mul,mul_one]

theorem on_shell (h : QED.Minkowski.dot p p = -m^2) : denC m 0 (cv p) = 0 := by
  rw [denC,dotC_cv,h]
  push_cast
  ring

theorem external (h : QED.Minkowski.dot p p = -m^2) (hk : denC m 0 (cv p+k) ≠ 0) :
    electronNumerator m p * slashC k * S m (cv p+k) = electronNumerator m p ∧
    S m (cv p+k) * slashC k * electronNumerator m p = electronNumerator m p := by
  have hn : electronNumerator m p = numC m (cv p) := by
    simp only [electronNumerator,numC,slashC_cv]
  rw [hn,diff_K m k (cv p)]
  constructor
  · rw [Matrix.mul_sub,Matrix.sub_mul,num_prod,on_shell h,zero_smul,zero_mul,sub_zero,
      mul_assoc,left_inverse hk,mul_one]
  rw [Matrix.mul_sub,Matrix.sub_mul,right_inverse hk,one_mul,mul_assoc,companion_prod,
      on_shell h,zero_smul,mul_zero,sub_zero]
end
end QED.ChainPilot.Twin.Ward
end
