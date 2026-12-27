/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeContract
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Verification of the rational spectator identity without exceptional masses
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

theorem rational (a b U : ℝ) (z : ℂ) (ha : z + a ≠ 0) (hb : z + b ≠ 0)
    (hu : z + U ≠ 0) (hab : (b:ℂ) - a ≠ 0) :
    ((a^2:ℝ):ℂ) * ((z+a)⁻¹*(z+U)⁻¹*(z+a)⁻¹) +
    ((b^2:ℝ):ℂ) * ((z+b)⁻¹*(z+U)⁻¹*(z+b)⁻¹) -
    ((2*a*b/(b-a):ℝ):ℂ) * ((z+a)⁻¹*(z+U)⁻¹ - (z+b)⁻¹*(z+U)⁻¹) =
      jump a b z * (jump a b z * Photon.pole z U * z) := by
  unfold jump Photon.pole
  push_cast
  field_simp
  ring

theorem second_line (hp : Physical P) (hu : small P ≤ U) (x : Vec) :
    diff P 0 (shifted P x) * combine P (small P) (big P) U (shifted P x) =
      metric P U (shifted P x) := by
  rw [metric_eq hp.toRegulated,normal hp.toRegulated,mul_assoc,
    mul_assoc (((P.m:ℂ)^2)⁻¹)]
  congr 1
  let k := shifted P x
  let q := scale P k
  let j := jump (small P) (big P) q
  have h (a : ℝ) (ha : small P ≤ a) : j * triple P a U k =
      (q+a)⁻¹*(q+U)⁻¹*(q+a)⁻¹ := by
    rw [triple,← mul_assoc]
    exact congrArg (· * (q+a)⁻¹) (multiply hp ha hu x)
  change j * combine P (small P) (big P) U k = _
  rw [combine,mul_sub,mul_add,mul_left_comm j _ (triple _ _ _ _),
    mul_left_comm j _ (triple _ _ _ _),mul_left_comm j _ (_ - _),
    h _ le_rfl,h _ (rising hp).le,mul_sub j]
  have hs (a : ℝ) (ha : small P ≤ a) : j * secant P a U k =
      (q+a)⁻¹*(q+U)⁻¹ := multiply hp ha hu x
  rw [hs _ le_rfl,hs _ (rising hp).le]
  exact rational _ _ _ q (transfer hp.toRegulated le_rfl x).1
    (transfer hp.toRegulated (rising hp).le x).1 (transfer hp.toRegulated hu x).1
    (by exact_mod_cast (sub_pos.mpr (rising hp)).ne')
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end
