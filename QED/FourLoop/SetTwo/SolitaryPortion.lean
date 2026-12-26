/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SolitaryIntegrable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The one-bubble share and its factorization into two independent integrals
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

def integralOf (P : Params) (f : ℝ → ℝ) := ∫ u, massBand P f u ∂μ

/-- Uniform changes of the level-one coefficients before multiplying by e⁴. -/
def portion (P : Params) : Slice :=
  let x := integralOf P (slope P)
  let y := integralOf P (valueShift P)
  let r := 32*π^4
  ⟨x/r,x/r,(x-y)/r⟩

def localPart (P : Params) (a b : ℝ) :=
  (1/2 : ℝ) * (chargeKernel P a * slope P b - 2 * (massKernel P a * valueShift P b))

def correction (P : Params) (v : ℝ × ℝ) :=
  Photon.Distinct.weight P v * localPart P (mass v.1) (mass v.2)

theorem amount_eq (hp : Physical P) (hd : Compatible P D) :
    amount P (portion P) =
      (1/2:ℝ) * (integralOf P (chargeKernel P) * integralOf P (slope P) -
        2 * (integralOf P (massKernel P) * integralOf P (valueShift P))) := by
  let s := portion P
  have he : measureTerm P s = fun u =>
      (3*s.charge-2*s.kinetic) * massBand P (chargeKernel P) u +
      (2*(s.mass-s.kinetic)) * massBand P (massKernel P) u := by
    funext u
    unfold measureTerm massBand kernel
    ring
  rw [amount,he,integral_add ((charge_int hp hd).const_mul _)
    ((mass_int hp hd).const_mul _),integral_const_mul,integral_const_mul]
  have hπ := Real.pi_ne_zero
  simp only [s,portion,integralOf]
  field_simp
  ring

theorem factorized (P : Params) : correction P = fun v =>
    (1/2:ℝ) * (massBand P (chargeKernel P) v.1 * massBand P (slope P) v.2 -
      2 * (massBand P (massKernel P) v.1 * massBand P (valueShift P) v.2)) := by
  funext v
  unfold correction Photon.Distinct.weight localPart massBand
  ring

theorem correction_int (hp : Physical P) (hd : Compatible P D) :
    Integrable (correction P) square ∧ ∫ v, correction P v ∂square = amount P (portion P) := by
  have h₁ := (charge_int hp hd).mul_prod (integrable hp).1
  have h₂ := ((mass_int hp hd).mul_prod (integrable hp).2).const_mul 2
  rw [factorized]
  refine ⟨(h₁.sub h₂).const_mul _,?_⟩
  rw [square,integral_const_mul,integral_sub h₁ h₂,integral_const_mul,integral_prod_mul,
    integral_prod_mul,amount_eq hp hd]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Solitary
end
