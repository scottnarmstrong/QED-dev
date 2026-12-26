/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMatch
public import QED.FourLoop.SetTwo.BalanceSites
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The shell allocation on a simple pole is exactly half the reference functional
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

theorem tail_eq (h : ∀ u, 0 ≤ u → R u = S u) (ha : 0 ≤ a) :
    photonTail R a = photonTail S a := by
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => h _ (add_nonneg ha (le_of_lt hx)))

theorem sites_eq (h : ∀ u, 0 ≤ u → R u = S u) :
    Balance.sites P R = Balance.sites P S := by
  have hv : seShellVal R P.m = seShellVal S P.m := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [tail_eq h (shellArg_nonneg P.m hx)]
  have hs : seShellSlope R P.m = seShellSlope S P.m := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have ha := shellArg_nonneg P.m hx
    simp only [tail_eq h ha,h _ ha]
  simp only [Balance.sites,Balance.derivative,hv,hs,tail_eq h (a:=0) le_rfl]

theorem radial_signal (hp : Regulated P) (T : ℝ) (hx : 0 ≤ x) :
    radial P (signal P T) x = Balance.single P T x := by
  have he : signal P T x = ((strength P * (x/(x+T*P.m^2)):ℝ):ℂ) := by
    rw [mul_comm T (P.m^2)]
    simp only [signal,simple,ofReal_mul,ofReal_div,ofReal_add]
  rw [radial,max_eq_left hx,he,ofReal_re,← mul_assoc,strength_cancel hp,one_mul,
    Balance.single,vpPhotonT]
  ring

theorem sites_signal (hp : Regulated P) (T : ℝ) :
    Balance.sites P (radial P (signal P T)) = Balance.sites P (Balance.single P T) :=
  sites_eq (fun _ => radial_signal hp T)

theorem at_signal (hp : Physical P) (hd : OrderNine.lower P D)
    (ht : 4*Tube.Second.threshold P^2 ≤ P.m^2*T) :
    hostValue P D (signal P T) = Cubic.host P P.mγ P.Λ T := by
  rw [← Cubic.complete_eq hp.he hp.hm hp.hγ hp.hL ((admits ht).pos hp.toRegulated),
    Local.complete hp.toRegulated,hostValue,response_signal hp hd ht,sites_signal hp.toRegulated,
    Balance.assemble hp.toRegulated,Soft.reading]
  have h : ∀ y : ℂ, Photon.alpha P * (Unity.divisor P * y) / Unity.divisor P =
      Photon.alpha P * y := by
    intro y
    have := Unity.divisor_ne hp.toRegulated
    field_simp
  rw [h,Photon.alpha,Complex.add_re,ofReal_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    Balance.size]
  have := hp.he
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
