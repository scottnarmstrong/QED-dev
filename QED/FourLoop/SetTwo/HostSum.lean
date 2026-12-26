/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostLinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Additivity of the physical normalization sites before removing either regulator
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

theorem Envelope.sum_tail (h : Envelope R A) (k : Envelope S H)
    (ha : 0 ≤ a) : photonTail (R+S) a = photonTail R a + photonTail S a :=
  integral_add (h.tail ha) (k.tail ha)

theorem Envelope.sum_value (h : Envelope R A) (k : Envelope S H) (m : ℝ) :
    seShellVal (R+S) m = seShellVal R m + seShellVal S m := by
  change _ = (∫ x in (0:ℝ)..1, valRow R m x) + ∫ x in (0:ℝ)..1, valRow S m x
  rw [seShellVal,← intervalIntegral.integral_add (h.value m) (k.value m)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [h.sum_tail k (shellArg_nonneg m hx),mul_add,valRow]

theorem Envelope.sum_slope (h : Envelope R A) (k : Envelope S H) (m : ℝ) :
    seShellSlope (R+S) m = seShellSlope R m + seShellSlope S m := by
  change _ = (∫ x in (0:ℝ)..1, slopeRow R m x) + ∫ x in (0:ℝ)..1, slopeRow S m x
  rw [seShellSlope,← intervalIntegral.integral_add (h.slope m) (k.slope m)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  simp only [h.sum_tail k (shellArg_nonneg m hx),Pi.add_apply,slopeRow]
  ring

theorem Envelope.sum_sites (h : Envelope R A) (k : Envelope S H) (P : Params) :
    Balance.sites P (R+S) = Balance.sites P R + Balance.sites P S := by
  simp only [Balance.sites,Balance.derivative,h.sum_value k,h.sum_slope k,
    h.sum_tail k (a:=0) le_rfl,Donor.linearForm]
  ring

theorem add (hp : Regulated P) (D : Ct) (hf : Acts P f) (hg : Acts P g) :
    hostValue P D (fun z => f z + g z) = hostValue P D f + hostValue P D g := by
  have hr : radial P (fun z => f z + g z) = radial P f + radial P g := by
    funext x
    simp only [radial,Pi.add_apply,Complex.add_re,mul_add,add_mul]
  have hd := response_add hp D hf hg
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  simp only [hostValue,hr,(hf.envelope hp).sum_sites (hg.envelope hp),hd,Soft.reading,
    add_div,Complex.add_re,mul_add]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
