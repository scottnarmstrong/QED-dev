/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FramePorts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contraction of a transformed tensor on an arbitrary attached graph
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}

variable (H : Legs C)

def network (U : Index κ → ℂ) (X : FermionLine C → Mat) (Y : PhotonLine C → Mat) (e : Pins nf na) :=
  ∑ x, if pins H x = e then U x * lines X Y x else 0

theorem external (e : Pins nf na) (M S T) (U : Index κ → ℂ)
    (X : FermionLine C → Mat) (Y : PhotonLine C → Mat) :
    (∑ p, outer M S T e p * network H U X Y p) =
      ∑ x, outer M S T e (pins H x) * (U x * lines X Y x) := by
  simp only [network,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

theorem contract {U V : Index κ → ℂ} {X X' : FermionLine C → Mat}
    {Y Y' : PhotonLine C → Mat}
    (hu : ∀ x, V x = ∑ y, kernel M S T x y * U y)
    (hx : ∀ f p, (∑ z : Pair, onSpin S T z p * X' f z.1 z.2) = X f p.1 p.2)
    (hy : ∀ g p, (∑ z : Pair, onLight M z p * Y' g z.1 z.2) = Y g p.1 p.2)
    (e : Pins nf na) :
    network H V X' Y' e = ∑ p, outer M S T e p * network H U X Y p := by
  rw [external]
  calc
    _ = ∑ x, ∑ y, (if pins H x = e then kernel M S T x y * lines X' Y' x else 0) * U y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hu,Finset.sum_mul]
      by_cases h : pins H x = e
      · simp only [h,↓reduceIte]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul,column M S T H]
      simp only [hx,hy,spinPorts,lightPorts,lines]
      ring

end
end QED.PowerCounting.Frame
end
