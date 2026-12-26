/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkOrigin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The fixed-regulator scalar is independent of both choices in the reduction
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

variable {D' : Ct} {g : ℂ → ℂ}

theorem same_node (hp : Regulated P) (hd : OrderNine.lower P D)
    (he : OrderNine.lower P D') (l : Fin r → Id) (t : Ends) (k : CVec) (a : Rule r) :
    node P D l t k a = node P D' l t k a := by
  obtain ⟨h₁,h₂,h₃⟩ := (hp.agree hd he).1 (.inl 0) 0 (by decide)
  cases a <;> simp only [node,event,Polarization.kinetic,h₁,h₂,h₃]

theorem same_test (hp : Regulated P) (hd : OrderNine.lower P D)
    (he : OrderNine.lower P D') (h : Set.EqOn f g (zone P))
    (C : Plate n r s) (p' p : Vec) (t : Ends) :
    test C P D p' p t f = test C P D' p' p t g := by
  funext x
  have hh := h (sampled_mem hp C.j x)
  unfold sampled at hh
  simp only [test,Plate.first,Plate.spin,weight,same_node hp hd he,hh]

theorem same_response (hp : Regulated P) (hd : OrderNine.lower P D)
    (he : OrderNine.lower P D') (h : Set.EqOn f g (zone P)) :
    response P D f = response P D' g := by
  have hv : total P D f = total P D' g := by
    funext p' p μ
    simp only [total,value,same_test hp hd he h]
  simp only [response,numerator,hv]

def Represents (P : Params) (a : ℝ) := ∃ D f, OrderNine.lower P D ∧ Valid P f ∧
  a = Soft.reading P (response P D f)

theorem represents (hp : Physical P) : ∃! a, Represents P a := by
  obtain ⟨D,hd⟩ := hp.toRegulated.lower_exists
  obtain ⟨f,hf⟩ := exists_valid hp
  refine ⟨_,⟨D,f,hd,hf,rfl⟩,?_⟩
  rintro _ ⟨D',g,he,hg,rfl⟩
  rw [same_response hp.toRegulated he hd (hg.agree hf hp.toRegulated)]

open scoped Classical in
def fixedRaw (P : Params) := if h : Physical P then (represents h).choose else 0

theorem fixedRaw_eq (hp : Physical P) (hd : OrderNine.lower P D) (hf : Valid P f) :
    fixedRaw P = Soft.reading P (response P D f) := by
  rw [fixedRaw,dite_eq_left hp]
  exact (represents hp).unique (represents hp).choose_spec.1 ⟨D,f,hd,hf,rfl⟩

theorem raw_at (hp : Physical P) (hd : OrderNine.lower P D) {η : ℝ} (hη : 0 < η) :
    OrderNine.At (Campaign.raw (lookup roster) .IIa) (fixedRaw P) η P D := by
  obtain ⟨f,hf⟩ := exists_valid hp
  rw [fixedRaw_eq hp hd hf]
  exact physical hp hd hf.1 hf.2 hη
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
