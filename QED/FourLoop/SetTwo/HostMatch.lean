/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostPole
public import QED.FourLoop.SetTwo.LocalComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recover the complete massive Pauli computation on each simple pole
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}
variable {R S : ℝ → ℝ} {A H : ℝ}

variable {g : ℂ → ℂ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

theorem weight_signal (hp : Regulated P) (T : ℝ) (k : CVec) :
    weight P (signal P T) k = Photon.alpha P * Photon.pole (Photon.scale P k) T := by
  have ha : (strength P:ℂ) = Photon.alpha P ^ 2 := by rw [strength,Photon.alpha,ofReal_pow]
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  have h := alpha_ne hp
  simp only [weight,signal,ha,simple,Photon.pole,Photon.scale,ofReal_mul,ofReal_pow]
  rw [div_add' _ _ _ (pow_ne_zero 2 hm),div_div_div_cancel_right₀ (pow_ne_zero 2 hm)]
  field_simp

theorem signal_value (hp : Regulated P) (T : ℝ) (C : Plate n r s) (D : Ct)
    (p' p : Vec) (t : Ends) :
    value C P D p' p t (signal P T) = Photon.alpha P * C.value P D p' p t T := by
  have he : test C P D p' p t (signal P T) =
      fun x => Photon.alpha P * C.unit P D p' p t x T := by
    funext x
    simp only [test,Plate.unit,weight_signal hp,mul_left_comm (Photon.alpha P)]
  rw [value,Plate.value,he,integral_const_mul,mul_left_comm (Photon.alpha P)]

theorem total_signal (hp : Regulated P) (D : Ct) (T : ℝ) :
    total P D (signal P T) =
      fun p' p μ => Photon.alpha P • Local.atScale P D T p' p μ := by
  funext p' p μ
  ext i j
  simp only [total,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Local.atScale,Ports.total,
    signal_value hp,← Finset.mul_sum,← mul_add,mul_left_comm (Photon.alpha P)]

theorem response_signal (hp : Physical P) (hd : OrderNine.lower P D)
    (ht : 4*Tube.Second.threshold P^2 ≤ P.m^2*T) :
    response P D (signal P T) = Photon.alpha P * (Unity.divisor P * Local.fixed P T) := by
  refine tendsto_nhds_unique (limit hp.toRegulated D (signal_acts hp.toRegulated ht)) ?_
  rw [total_signal hp.toRegulated]
  exact (Local.atScale_pauli hp (admits ht) hd).smul _
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
