/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostSlots
public import QED.FourLoop.SetTwoB.TwinHostPhoton
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing each order of the marked and unmarked metric lines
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

def scalar (P : Params) (b T : ℝ) (x : E 2) (d : Bool) :=
  let w := mainLine P 2 x
  metric (high P b) T (w (idx d)) * diff P 0 (w (idx (!d)))

theorem word (hp : Physical P) (hb : Single.Resolvent.floorMass P ≤ b^2)
    (D : Ct) (p' p : Vec) (t : Ends) (T : ℝ) (x : E 2) (d : Bool) (i : Fin 6) :
    let w := mainLine P 2 x
    test (bare (slot d i)) P D p' p t (adjust P b T) x =
      currentFactor P * scalar P b T x d *
        ∑ q : Quad, link Ports.eta Ports.eta q *
          spine P p' p w q t.2.2 i t.1 t.2.1 := by
  intro w
  obtain ⟨hj,hk⟩ := slots d i
  dsimp only [test,first]
  rw [← (arrange i).sum_comp,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have he := endpoint d i q
  dsimp only at he
  simp only [Plate.spectators,Fintype.prod_unique,show (default : Fin 1) = 0 from rfl,
    entry_eq,hj,hk,mul_assoc,weighted_pure hp hb,← he,Ports.light,show (1:ℕ)+1 = 2 from rfl]
  unfold currentFactor scalar
  dsimp only [w]
  ring

theorem words (hp : Physical P) (hb : Single.Resolvent.floorMass P ≤ b^2)
    (D : Ct) (p' p : Vec) (t : Ends) (T : ℝ) (x : E 2) (d : Bool) :
    let w := mainLine P 2 x
    (∑ i, test (bare (slot d i)) P D p' p t (adjust P b T) x) =
      currentFactor P * scalar P b T x d *
        series P.m p' p (w 0) (w 1) Ports.eta Ports.eta t.2.2 t.1 t.2.1 := by
  intro w
  simp only [word hp hb,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [series,← spine_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  rfl
end
end QED.ChainPilot.Twin.Ward.Host
end
