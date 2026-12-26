/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No differentiation hypothesis is needed for the electron reading
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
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
open Matrix QED.ChainProof.SetANestedAt
variable {k : ℕ} {s a c b : ℝ}
open QED.GradedProof QED.GradedProof.GEx2
open QED.Dirac QED.OneLoop
variable {m r : ℝ}

theorem axis_inside (hp : Regulated P) :
    -(P.m + collar P)^2 < dot (shellPath P.m 0) (shellPath P.m 0) := by
  rw [shellPath,axis_sq,zero_sub,neg_sq,collar_sq hp]
  linarith only [interval_pos hp (b:=9) (by decide)]

theorem self_derivative (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4) :
    AnalyticAt ℝ (scalar P.m (self0 P D k)) (-P.m) ∧
    HasDerivAt (scalar P.m (self0 P D k))
      (massSlope P.m (self0 P D k) (selfD P D k (shellPath P.m))) (-P.m) :=
  mass_derivative (vary_self hp hd hk (axis_inside hp) (curve_shell P.m))

/-- A finite linear combination of the value and the integral of the first
variation. Its imaginary part must also vanish for a real reading. -/
def massReading (P : Params) (D : Ct) :=
  massSlope P.m (self0 P (cleared D 2) 3) (selfD P (cleared D 2) 3 (shellPath P.m))

theorem slope_eq (hp : Regulated P) (hd : OrderNine.lower P D) :
    (readings0 P D).slope = (massReading P D).re :=
  congrArg Complex.re (self_derivative hp (clear_lower hd) (k:=3) (by decide)).2.deriv

def ShapeCheck (P : Params) (F : Vec → M4) (H : M4) (s a : ℝ) :=
  (∃ r > 0, r ≤ collar P ∧ ∀ p : Vec, -(P.m+r)^2 < dot p p →
    F p = form P.m (coeffA F) (coeffB P.m F) p) ∧
  scalar P.m F (-P.m) = s ∧ massSlope P.m F H = a

theorem shape_iff {F : Vec → M4} {H : M4}
    (h : HasDerivAt (scalar P.m F) (massSlope P.m F H) (-P.m)) :
    MassCheck P.m (collar P) F s a ↔ ShapeCheck P F H s a :=
  and_congr Iff.rfl (and_congr Iff.rfl ⟨fun hd => h.unique hd,fun he => he ▸ h⟩)

theorem mass_shape (hp : Regulated P) (hd : OrderNine.lower P D) :
    SelfData P (OrderNine.flavors P) (cleared D 2) 3 electron s a ↔
      ShapeCheck P (self0 P (cleared D 2) 3)
        (selfD P (cleared D 2) 3 (shellPath P.m)) s a :=
  (mass_iff hp (clear_lower hd)).trans ((mass_check hp).trans
    (shape_iff (self_derivative hp (clear_lower hd) (by decide)).2))

end
end QED.PowerCounting
end
