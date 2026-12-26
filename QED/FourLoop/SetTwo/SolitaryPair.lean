/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryPortion
public import QED.FourLoop.Roster.FeedAux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Independence from lower counterterms of both marked photon lines
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel.Solitary
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
open QED.OrderNine.VertexReduction (Core)
open QED.OrderNine.Campaign.Spectator (up bills price)
variable {c : Core}
open Photon (plain vp feed_eq)
open QED.ChainPilot.KS (Physical)
variable {i : Fin 5} {S : Outer 1}
open QFT.Corner (J μ inside)
open Photon.Distinct (part density)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QFT.Fold.Extension (region)
open QFT.Fold.Extension QFT.Fold
open QED.ChainPilot.Same.Folded
open Photon (scale scalar)
open Photon.Distinct (weight_int part_eq)
open QED.ChainProof.SetANest
variable {u T : ℝ}
open Ports
variable {n a : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.Cubic (charge)
open QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open scoped Real
open Donor (Slice)
variable {s : Slice}
open QED.ChainProof.SetCK
open QFT.Corner (square)
variable {v : ℝ × ℝ}

theorem alone (P : Params) (D : Ct) :
    Photon.Distinct.sample P D = Photon.Distinct.sample P Campaign.Source.Reduction.off := by
  rfl

theorem remove_lower (P : Params) (D : Ct) :
    Photon.Distinct.response P D = Photon.Distinct.response P Campaign.Source.Reduction.off := by
  funext v
  simp only [Photon.Distinct.response,Photon.Distinct.image,Photon.Distinct.numerator,alone P D]

def pairValue (P : Params) (a b : ℝ) :=
  Soft.reading P (Photon.Distinct.image P Campaign.Source.Reduction.off (a,b))

def summand (P : Params) (v : ℝ × ℝ) :=
  Photon.Distinct.weight P v * (pairValue P (mass v.1) (mass v.2) +
    localPart P (mass v.1) (mass v.2))

theorem sum_at (P : Params) (v : ℝ × ℝ) :
    summand P v = Soft.reading P (Photon.Distinct.response P Campaign.Source.Reduction.off v) + correction P v := by
  simp only [summand,pairValue,correction,Photon.Distinct.response,Photon.Distinct.masses,
    Soft.reading,mul_div_assoc,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  ring

def full (P : Params) := ∫ v, summand P v ∂square

theorem add_parts (hp : Physical P) (hd : OrderNine.lower P D) :
    Integrable (summand P) square ∧
    full P = Photon.Distinct.rawIIb P D + amount P (portion P) := by
  have h := (Photon.Distinct.pauli hp hd).1
  rw [remove_lower] at h
  have h₁ : Integrable (fun v => Soft.reading P (Photon.Distinct.response P Campaign.Source.Reduction.off v)) square :=
    (h.div_const (Unity.divisor P)).re.const_mul _
  obtain ⟨h₂,h₃⟩ := correction_int hp (compatible hd)
  rw [show summand P = _ from funext (sum_at P),full,show summand P = _ from funext (sum_at P)]
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,h₃,Photon.Distinct.rawIIb,remove_lower P D]
  unfold Soft.reading
  rw [integral_const_mul,←integral_div]
  congr 2
  exact integral_re (h.div_const (Unity.divisor P))
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
