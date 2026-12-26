/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlipExtract
public import QED.FourLoop.PowerCounting.DiskTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The derivative of the spin-flip current uses sixteen scalar entries
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.SpinFlip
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
open Matrix QED.Dirac QED.OneLoop
open QED.ChainProof
open QED.TwoLoop.PauliZero (restMomentum)
variable {m t e : ℝ} {V : OrderNine.Vertex} {F : ℂ × ℂ}

def minus (V : OrderNine.Vertex) (i j : Fin 4) := V 0 i j - V 3 i j

def movingPart (V : OrderNine.Vertex) :=
  minus V 0 1 + minus V 0 3 + minus V 2 1 + minus V 2 3

def spinPart (V : OrderNine.Vertex) :=
  minus V 0 2 + minus V 2 2 + minus V 3 1 + minus V 3 3

def sixteen (V W : OrderNine.Vertex) := movingPart W - spinPart V

theorem expanded (t : ℝ) (V : OrderNine.Vertex) :
    signal t V = movingPart V - (t:ℂ) * spinPart V + (t:ℂ)*t*minus V 3 2 := by
  simp only [signal,read,sandwich,outSpin,inSpin,movingPart,spinPart,minus,Matrix.mulVec,
    dotProduct,Fin.sum_univ_four,Matrix.sub_apply]
  simp
  ring

variable {X : ℝ → OrderNine.Vertex} {W : OrderNine.Vertex}

theorem signal_derivative
    (h : ∀ μ i j, HasDerivAt (fun t => X t μ i j) (W μ i j) 0) :
    HasDerivAt (fun t => signal t (X t)) (sixteen (X 0) W) 0 := by
  have hm (i j) : HasDerivAt (fun t => minus (X t) i j) (minus W i j) 0 :=
    (h 0 i j).sub (h 3 i j)
  have ha : HasDerivAt (fun t => movingPart (X t)) (movingPart W) 0 :=
    (((hm 0 1).add (hm 0 3)).add (hm 2 1)).add (hm 2 3)
  have hb : HasDerivAt (fun t => spinPart (X t)) (spinPart W) 0 :=
    (((hm 0 2).add (hm 2 2)).add (hm 3 1)).add (hm 3 3)
  have hi := (hasDerivAt_id' (0:ℝ)).ofReal_comp
  simp_rw [expanded]
  simpa [sixteen] using! (ha.sub (hi.mul hb)).add ((hi.mul hi).mul (hm 3 2))

theorem outgoing_curve (m : ℝ) : Curve (outgoing m) := by
  let U (z : ℂ) : CVec := ![m*(1+z^2/2),m*z,0,m*(z^2/2)]
  refine ⟨U,?_,?_⟩
  · apply differentiable_pi.mpr
    intro i
    fin_cases i <;> simp [U] <;> fun_prop
  · intro t
    funext i
    fin_cases i <;> simp [U,cv,outgoing]

theorem incoming_curve (m : ℝ) : Curve (incoming m) := by
  obtain ⟨U,hd,he⟩ := outgoing_curve m
  exact ⟨fun z => U (-z), hd.comp differentiable_neg,
    fun t => by simpa only [incoming,ofReal_neg] using he (-t)⟩

end
end QED.PowerCounting.SpinFlip
end
