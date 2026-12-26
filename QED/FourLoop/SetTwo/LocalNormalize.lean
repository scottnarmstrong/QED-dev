/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact complex normalization of the charge and mass kernels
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

def cg (P : Params) (T : ℝ) :=
  I * Photon.alpha P ^ 2 * charge (P.mγ/P.m) (P.Λ/P.m) T

def cm (P : Params) (T : ℝ) :=
  I * Photon.alpha P ^ 2 * vpInsertW T (Photon.small P) (Photon.large P)

theorem base_eq (P : Params) : base P = Photon.alpha P * jump P := rfl

theorem kg (e : ℝ) : kappa e = (e:ℂ)^3 / (16*(π:ℂ)^4) := by
  rw [kappa,mul_pow]
  push_cast
  have hc : (I : ℂ) ≠ 0 := I_ne_zero
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

theorem unit_g (hp : Regulated P) (ht : Photon.admits P T) :
    base P * G₀ P T = Unity.divisor P * cg P T := by
  have h : (jump P:ℂ) * atG P T 0 =
      Photon.alpha P * charge (P.mγ/P.m) (P.Λ/P.m) T := by
    rw [← ofReal_mul,atG,mul_left_comm,scaled_G hp ht,Photon.alpha,← ofReal_mul]
    congr 1
    ring
  rw [G₀,base_eq,cg,Unity.divisor,gainG]
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  calc
    _ = 64 * (P.e : ℂ) * (P.m:ℂ)^5 * (I * Photon.alpha P * (jump P * (atG P T 0:ℂ))) := by
      field_simp
    _ = _ := by rw [h]; ring

theorem unit_m (hp : Regulated P) (ht : Photon.admits P T) :
    base P * M₀ P T d = Unity.divisor P * cm P T / P.m := by
  have h := congrArg Complex.ofReal (scaled_M hp ht d)
  rw [ofReal_mul] at h
  rw [M₀,base_eq,cm,Unity.divisor,gainM,kg]
  calc
    _ = Photon.alpha P * (I * ((π^2/6:ℝ):ℂ) * (4*((P.e:ℂ)^3 / (16*(π:ℂ)^4))) *
      (64 * (P.m:ℂ)^6)) * (jump P * (atM P T d 0:ℂ)) := by ring
    _ = _ := by
      rw [h,Photon.alpha]
      push_cast
      have hm := ofReal_ne_zero.mpr hp.hm.ne'
      have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
      ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
