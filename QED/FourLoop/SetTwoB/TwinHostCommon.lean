/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostMean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Changing the spectator mass without moving the two-loop contour
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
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
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open Single.Resolvent (floorMass)
variable {d : ℝ}

theorem valid_high (hp : Physical P) (hd : P.mγ < d) : Physical (high P d) :=
  ⟨⟨hp.he,hp.hm,hp.hγ,hp.hγ.trans hd,hp.h₁,hp.h₂,hp.ha,hp.hb⟩,hd,hp.ht⟩

theorem same_delta (hp : Physical P) (hd : P.mγ < d) :
    Marked.Coil.delta (high P d) = Marked.Coil.delta P := by
  simp only [Marked.Coil.delta,high,min_eq_left hd.le,min_eq_left hp.hL.le]

theorem same_line (hp : Physical P) (hd : P.mγ < d) :
    mainLine (high P d) L = mainLine P L := by
  funext x
  simp only [mainLine,same_delta hp hd]

theorem floor_le (hp : Regulated P) : floorMass P ≤ 4 * P.m^2 := by
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Tube.Second.threshold_pos hp).le (min_le_left _ _) _) (by norm_num)

theorem eligible_mass (hp : Regulated P) (ht : 4 ≤ T) :
    floorMass P ≤ P.m^2*T :=
  (floor_le hp).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht (sq_nonneg _))

theorem eligible_cut (hp : Regulated P) (hb : 2*P.m ≤ b) :
    floorMass P ≤ b^2 := by
  calc
    floorMass P ≤ 4 * P.m^2 := floor_le hp
    _ = (2*P.m)^2 := by ring
    _ ≤ b^2 := pow_le_pow_left₀ (by have := hp.hm; positivity) hb _

def density (P : Params) (T : ℝ) (F : CVec → ℂ) (p' p : Vec) (x : E 2) :=
  let w := mainLine P 2 x
  (constant P) * (metric P T (w 0) * F (w 1) * pauliNum P.m p' p (Axial.pair P.m p' p (w 0) (w 1)))

def compensate (P : Params) (d T : ℝ) := adjust (high P d) P.Λ T

theorem applies (hp : Physical P) (hd : P.mγ < d) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T)
    (D : Ct) (hh : band P p' p) :
    Average (density P T (diff (high P d) 0) p' p)
      (pauliNum P.m p' p (total (high P d) D (compensate P d T) p' p)) := by
  have h := valid_high hp hd
  have hb' := eligible_cut h.toRegulated (b:=P.Λ) hb
  have ht' := eligible_mass h.toRegulated ht
  have he : band (high P d) p' p := by rw [band,same_delta hp hd]; exact hh
  have hx := Gives.project (F:=joint (high P d) P.Λ T p' p)
    (joint_mean h hb' ht' D he) P.m p' p
  refine hx.eq fun x => ?_
  unfold joint
  simp only [density,scalar,same_line hp hd,idx,Bool.not_true,pauliNum_smul]
  exact (mul_assoc (constant P) _ _).symm
end
end QED.ChainPilot.Twin.Ward.Host
end
