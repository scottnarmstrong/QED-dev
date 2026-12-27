/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Changing from photon masses to their dimensionless squares
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host.Probe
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
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical

variable {n r s L : ℕ} {C : Plate n r s}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open Single.Resolvent (floorMass)
variable {d : ℝ}

open Ports.Uniform (Cover)
variable {G H : CVec → ℂ} {c : ℝ}

open Photon (small scale)
variable {a y : ℝ}

def energy (P : Params) (a : ℝ) := P.m * Real.sqrt a

theorem scale_sq (hp : Regulated P) (ha : 0 ≤ a) :
    (energy P a / P.m)^2 = a := by
  rw [energy,mul_div_cancel_left₀ _ hp.hm.ne',Real.sq_sqrt ha]

theorem higher (hp : Regulated P) (ha : small P < a) : P.mγ < energy P a := by
  have hr : P.mγ/P.m < Real.sqrt a :=
    (Real.lt_sqrt (div_nonneg hp.hγ.le hp.hm.le)).mpr ha
  rw [energy,mul_comm]
  exact (div_lt_iff₀ hp.hm).mp hr

def jump (a b : ℝ) (z : ℂ) := (z+a)⁻¹ - (z+b)⁻¹

theorem mass (hp : Regulated P) (c : ℝ) (k : CVec) :
    denC c 0 k = (P.m:ℂ)^2 * (scale P k + (((c/P.m)^2:ℝ):ℂ)) := by
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  rw [denC,scale]
  push_cast
  field_simp
  ring

theorem normal (hp : Regulated P) (k : CVec) :
    diff P 0 k = ((P.m:ℂ)^2)⁻¹ * jump (small P) (big P) (scale P k) := by
  rw [diff,mass hp,mass hp,mul_inv,mul_inv,jump,mul_sub]
  rfl

theorem with_energy (hp : Regulated P) (ha : 0 ≤ a) (k : CVec) :
    diff (high P (energy P a)) 0 k = ((P.m:ℂ)^2)⁻¹ * jump (small P) a (scale P k) := by
  change (denC P.mγ 0 k)⁻¹ - (denC (energy P a) 0 k)⁻¹ = _
  rw [mass hp,mass hp,scale_sq hp ha,mul_inv,mul_inv,jump,mul_sub]
  rfl

theorem metric_eq (hp : Regulated P) (U : ℝ) (k : CVec) :
    metric P U k = diff P 0 k *
      (jump (small P) (big P) (scale P k) * Photon.pole (scale P k) U * scale P k) := by
  rw [metric,Ward.radial,pow_two,normal hp,scale]
  ring
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
