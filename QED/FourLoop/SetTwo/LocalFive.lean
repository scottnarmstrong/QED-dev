/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalLevel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The five Pauli limits with the actual lower-order counterterms
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}
open QED.ChainProof.HCBB2 QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalfAtAssembly
open QED.OneLoop.VertexLimit
open QED.Integration (feynmanMeasure)
open scoped Real
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open QED.ChainPilot.Cubic (charge)

def vertexTerm (P : Params) (T : ℝ) := ladder P * charge (P.mγ/P.m) (P.Λ/P.m) T
def massTerm (P : Params) (T : ℝ) :=
  massPart P * vpInsertW T (Photon.small P) (Photon.large P)

def lift (P : Params) (x : ℝ) := I * Photon.alpha P ^ 3 * (x:ℂ)
def vertex (P : Params) (T : ℝ) := lift P (vertexTerm P T)
def electron (P : Params) (T : ℝ) := lift P (-vertexTerm P T - massTerm P T/2)
def both (P : Params) (T : ℝ) := lift P (vertexTerm P T - massTerm P T)

theorem current_pauli (hp : Regulated P) (ht : Photon.admits P T) (hd : lower P D) (i : Fin 3) :
    PiecePauli P.m (Unity.read (current i) P D T) (Unity.divisor P * vertex P T) := by
  have h := current_limit hp ht D i
  rw [mul_right_comm,unit_g hp ht,level_charge hp hd] at h
  convert h using 1
  unfold vertex lift vertexTerm cg
  push_cast
  ring

theorem kinetic_pauli (hp : Regulated P) (ht : Photon.admits P T) (hd : lower P D) (i : Fin 2) :
    PiecePauli P.m (Unity.read (kinetic i) P D T) (Unity.divisor P * electron P T) := by
  have h := kinetic_limit hp ht D i
  have hw : w P D = -(Photon.alpha P * ladder P) := by
    rw [w,← (level hp hd).1,level_charge hp hd]
  have hb : b P D = -(Photon.alpha P * massPart P / 2) * P.m := by
    rw [b,← level_mass hp hd,ofReal_sub,ofReal_mul]
    ring
  rw [mul_add,mul_left_comm _ (w P D),mul_left_comm (base P) (b P D),
    unit_g hp ht,unit_m hp ht,hw,hb] at h
  convert h using 1
  unfold electron lift vertexTerm massTerm cg cm
  push_cast
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  field_simp
  ring

theorem aggregate (P : Params) (T : ℝ) :
    (∑ _ : Fin 3, vertex P T) + (∑ _ : Fin 2, electron P T) = both P T := by
  rw [Fin.sum_univ_three,Fin.sum_univ_two,vertex,electron,both,lift,lift,lift]
  push_cast
  ring

theorem lift_norm (hp : Regulated P) (x : ℝ) : kerNorm P (lift P x) = x := by
  have he := hp.he
  unfold kerNorm lift
  rw [← mul_assoc,← mul_assoc,one_div,inv_mul_cancel₀ I_ne_zero,one_mul,
    Photon.alpha,← ofReal_pow,← ofReal_mul,ofReal_re]
  field_simp [Real.pi_ne_zero]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
