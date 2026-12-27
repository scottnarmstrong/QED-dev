/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two possible metric insertions have the same electron word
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

def slot : Bool → Fin 6 → Fin 12
  | true => id₀
  | false => id₁

def idx : Bool → Fin 2
  | true => 0
  | false => 1

theorem slots : ∀ d i, (bare (slot d i)).j = idx d ∧
    ((bare (slot d i)).other 0).1 = idx (!d) := by decide +kernel

theorem endpoint (d : Bool) (i : Fin 6) (q : Quad) :
    let l := arrange i q
    let C := bare (slot d i)
    Ports.eta (l (C.other 0).2.1) (l (C.other 0).2.2) * Ports.eta (l C.a) (l C.b) =
      link Ports.eta Ports.eta q := by
  cases d
  · fin_cases i <;> rfl
  intro l C
  rw [mul_comm]
  fin_cases i <;> rfl

theorem entry_eq (d : Bool) (P : Params) (D : Ct) (p' p : Vec) (w : CLoops 2)
    (q : Quad) (t : Ends) (i : Fin 6) :
    (bare (slot d i)).spin P D p' p t 0 w (arrange i q) =
      vertexFactor P * spine P p' p w q t.2.2 i t.1 t.2.1 := by
  rw [← spine_entry P D p' p w q t i]
  cases d
  · obtain ⟨_,_,hr,hg⟩ := Photon.Distinct.both i
    simp only [slot,Plate.spin,hr,hg]
  rfl

theorem regroup (g : Fin 12 → ℂ) :
    (∑ i, g i) = (∑ i, g (slot true i)) + ∑ i, g (slot false i) := by
  simp only [Fin.sum_univ_succ]
  change _ = (g 9 + (g 10 + (g 3 + (g 0 + (g 5 + (g 6 + 0)))))) +
    (g 8 + (g 11 + (g 2 + (g 1 + (g 4 + (g 7 + 0))))))
  ring!
end
end QED.ChainPilot.Twin.Ward.Host
end
