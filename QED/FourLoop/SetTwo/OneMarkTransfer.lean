/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkStable
public import QED.FourLoop.SetTwo.SolitaryEquivalent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two-loop photon share of the five open normalization terms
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

def units (P : Params) := 16*π^4 / P.e^4

def line (P : Params) (s : ℝ) := units P * setAR P P.mγ P.Λ P.M₁ P.M₂ s

def shell (P : Params) := Balance.sites P (line P) / 2

def portion (P : Params) : Donor.Slice :=
  let x := Balance.derivative P (line P)
  let y := seShellVal (line P) P.m
  let r := 128*π^6
  ⟨x/r,x/r,(x-y)/r⟩

theorem portion_eq (P : Params) : 64*π^6 * (portion P).apply P = shell P := by
  have hπ := Real.pi_ne_zero
  simp only [portion,Donor.Slice.apply,shell,Balance.sites,Donor.linearForm]
  field_simp
  ring

def deduct : Change := fun P D => Donor.remove (portion P) D

def Sends (g : Scheme) := g.afterA = deduct

def scheme : Scheme where
  afterA := deduct
  afterC := Balance.deduct deduct
  afterIII := Balance.deduct deduct
  afterBox := Balance.deduct deduct
  pure := Balance.deduct deduct
  spectator := Solitary.deduct

theorem sends : Sends scheme ∧ Solitary.Sends scheme ∧ Balance.Sends scheme := ⟨rfl,rfl,rfl⟩

theorem transfer (hp : Physical P) (D : Ct) {g : Scheme} (hg : Sends g)
    {η : ℝ} (hη : 0 < η) : OrderNine.At
      (Campaign.raw (lookup roster) .V - alter (Campaign.raw (lookup roster) .V) g.afterA)
      (shell P) η P D := by
  have hw := Balance.change_at openSector g.afterA
    (D:=D) (open_at hp.toRegulated (g.afterA P D) (half_pos hη))
  have h := (open_at hp.toRegulated D (half_pos hη)).add hw.neg
  have he : openValue P D - openValue P (g.afterA P D) = (shell P:ℂ) := by
    rw [show g.afterA = _ from hg,deduct,Donor.subtract_share hp,portion_eq]
  rw [←sub_eq_add_neg,←sub_eq_add_neg,he,add_halves] at h
  rw [open_job]
  exact h

def full (P : Params) := fixedRaw P + shell P
def contribution (g : Scheme) := routed (lookup roster) g .IIa

theorem at_fixed (hp : Physical P) (hd : OrderNine.lower P D) {g : Scheme} (hg : Sends g)
    {η : ℝ} (hη : 0 < η) : OrderNine.At (contribution g) (full P) η P D := by
  have h := (raw_at hp hd (half_pos hη)).add (transfer hp D hg (half_pos hη))
  rw [add_halves,←ofReal_add] at h
  rw [contribution,two_loop_insertion]
  exact h
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
