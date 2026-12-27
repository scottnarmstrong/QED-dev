/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisBoundary
public import QED.FourLoop.SetTwoB.TwinAxisWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quadratic test functions for an invariant scalar density
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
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
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

variable {A B : Vec → ℂ}

def component (P : Params) (p : Vec) (A B : Vec → ℂ) (i : Id) (x : Vec) :=
  A x * cov (shifted P x) i + B x * cov (cv p + shifted P x) i

structure Density (P : Params) (p : Vec) (f A B : Vec → ℂ) : Prop where
  size : Order (-8) f
  boundA : Order (-10) A
  boundB : Order (-10) B
  track : ∀ i, Tracks i f (component P p A B i)

theorem density (hf : Invariant P 0 n f) (hg : Invariant P (cv p) a g) (h : n+a ≤ -8) :
    ∃ A B, Density P p (fun x => f x * g x) A B := by
  obtain ⟨A,hA,hf'⟩ := hf.grad
  obtain ⟨B,hB,hg'⟩ := hg.grad
  refine ⟨_,_,(hf.size.mul hg.size).mono h,
    (hA.mul hg.size).mono (by omega),(hf.size.mul hB).mono (by omega),?_⟩
  intro i
  refine ((hf' i).mul (hg' i)).eq ?_
  intro x
  simp only [component,zero_add]
  ring

theorem Density.deriv (h : Density P p f A B) (hp : Regulated P) (i : Id) :
    Order (-9) (component P p A B i) :=
  (h.boundA.mul ((coordinate hp i).left (signAt i))).add
    (h.boundB.mul ((grow hp (cv p) (Drive.Growth.coord i)).left (signAt i)))

theorem Density.test (h : Density P p f A B) (hp : Regulated P) (i j k : Id) :
    NullIntegral (fun x =>
      ((if j = i then 1 else 0) * shifted P x k +
        shifted P x j * (if k = i then 1 else 0)) * f x +
        shifted P x j * shifted P x k * component P p A B i x) := by
  have hj := coordinate hp j
  have hk := coordinate hp k
  have ha := ((entry P i j).mul (entry P i k)).mul (h.track i)
  have hb := (hj.mul hk).mul h.size
  have hc := (((hk.left (if j = i then 1 else 0)).add
    (hj.right (if k = i then 1 else 0))).mul h.size).add ((hj.mul hk).mul (h.deriv hp i))
  exact ⟨hc.int (by decide),ha.integral_zero hb (by decide) hc (by decide)⟩
end
end QED.ChainPilot.Twin.Ward.Axial
end
